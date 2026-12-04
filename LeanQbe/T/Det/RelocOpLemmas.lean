/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCmpLemmas

/-!
# Relocatable-IR Operation Soundness (`checkOpCode_sound` & `checkOp_sound`)

Proves soundness of `checkOpCode` and `checkOp` (`RelocCheck.lean`) with respect to
`evalOp` (`FlatInterp.lean`): every accepted deterministic `OpCode` preserves `RelocEnvRel`
across any `GoodPair`.
-/

namespace LeanQbe.T

public section

/-! ## 1. BitVec Subtraction Helpers -/

private theorem bv64_sub_cancel_delta {a₁ b₁ δ : BitVec 64} :
    a₁ - b₁ = (a₁ + δ) - (b₁ + δ) := by
  have h0 : δ + -δ = 0#64 := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc a₁ + -b₁ = 0#64 + (a₁ + -b₁) := (BitVec.zero_add _).symm
    _ = (δ + -δ) + (a₁ + -b₁) := by rw [h0]
    _ = a₁ + δ + (-b₁ + -δ) := by ac_rfl

private theorem bv64_sub_ofNat_offset {off : Nat} {b : BitVec 64} (hle : b.toNat ≤ off)
    (base : BitVec 64) :
    base + BitVec.ofNat 64 off - b = base + BitVec.ofNat 64 (off - b.toNat) := by
  have hb_of : BitVec.ofNat 64 b.toNat = b :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt b.isLt)
  have h1 : BitVec.ofNat 64 (off - b.toNat) + BitVec.ofNat 64 b.toNat = BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [hb_of] at h1
  rw [← h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem bv64_sub_same_base (base a b : BitVec 64) :
    (base + a) - (base + b) = a - b := by
  rw [BitVec.add_comm base a, BitVec.add_comm base b]
  exact (bv64_sub_cancel_delta (a₁ := a) (b₁ := b) (δ := base)).symm

private theorem checkSubBits_ptrDiff_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {ka kb : RKind} {r₁ r₂ : RegionId}
    {a₁ b₁ a₂ b₂ : BitVec n} {vis : List VarInfo}
    (hpa : ptrRegion? ka = some r₁) (hpb : ptrRegion? kb = some r₂)
    (hva : ValRel cfg ρ₁ ρ₂ ka (.bits n) a₁ a₂)
    (hvb : ValRel cfg ρ₁ ρ₂ kb (.bits n) b₁ b₂)
    (hchk : (if (n == 64) = true then
      match ptrRegion? ka, ptrRegion? kb with
      | some r₁, some r₂ =>
          if (r₁ < cfg.numRegions && r₁ == r₂) = true then some [.ofKind (.scal .any)] else none
      | _, _ => none
    else none) = some vis) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
        (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
  split at hchk
  · next hn64 =>
    simp only [beq_iff_eq] at hn64; subst hn64
    rw [hpa, hpb] at hchk; dsimp only at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨_, rfl⟩; cases hchk
      obtain ⟨_, ha2⟩ := ptrRegion?_sound hpa hva
      obtain ⟨_, hb2⟩ := ptrRegion?_sound hpb hvb
      rw [ha2, hb2]
      exact ⟨rfl, henv.push_ofKind ⟨bv64_sub_cancel_delta, trivial⟩⟩
    · cases hchk
  · cases hchk

/-! ## 2. Per-OpCode Bitwise / Arithmetic / Boolean Soundness Helpers -/

private theorem checkSubBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.sub (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.sub (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.sub (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, lift2, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none =>
              rw [hai, hbi] at hchk
              rcases va with ⟨ka, _, _⟩
              cases ka with
              | scal sa => cases sa <;> cases hchk
              | ptr _ bnd => cases bnd <;> cases hchk
              | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk
            | some vb =>
              rw [hai, hbi] at hchk
              have hva := (argInfo_sound henv hai ha1 ha2).1
              have hvb := (argInfo_sound henv hbi hb1 hb2).1
              have hfin : ∀ k, vis = [.ofKind k] →
                  ValRel cfg ρ₁ ρ₂ k (.bits n) (a₁ - b₁) (a₂ - b₂) →
                  vis.length = 1 ∧
                    RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
                      (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
                      (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
                intro k rfl hv; exact ⟨rfl, henv.push_ofKind hv⟩
              rcases va with ⟨ka, _, _⟩; rcases vb with ⟨kb, _, _⟩
              dsimp only at hchk hva hvb
              cases ka with
              | scal sa =>
                cases kb with
                | scal sb =>
                  cases hchk; apply hfin _ rfl
                  rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
                  refine ⟨rfl, ?_⟩
                  cases sa with
                  | range lo₁ hi₁ s₁ =>
                    cases sb with
                    | range lo₂ hi₂ _ =>
                      dsimp only; split
                      · next hcond =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                        rcases hsa with ⟨hlo1, hhi1, hd1⟩; rcases hsb with ⟨hlo2, hhi2, _⟩
                        have hsub : (a₁ - b₁).toNat = a₁.toNat - b₁.toNat :=
                          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
                        refine ⟨by omega, by omega, ?_⟩
                        split
                        · next heq =>
                          simp only [beq_iff_eq] at heq
                          have : (a₁ - b₁).toNat - (lo₁ - hi₂) = a₁.toNat - lo₁ := by omega
                          rw [this]; exact hd1
                        · exact Nat.one_dvd _
                      · trivial
                    | any | regCap _ _ => trivial
                  | regCap r lo =>
                    cases sb with
                    | range _ hi₂ _ =>
                      dsimp only; split
                      · next hcond =>
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        rcases hcond with ⟨rfl, hle⟩
                        rcases hsa with ⟨hr, hlo, hhi⟩; rcases hsb with ⟨_, hhi2, _⟩
                        have hsub : (a₁ - b₁).toNat = a₁.toNat - b₁.toNat :=
                          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
                        exact ⟨hr, by omega, by omega⟩
                      · trivial
                    | any | regCap _ _ => trivial
                  | any => trivial
                | hdr r lo hi st =>
                  cases sa with
                  | range lo_a hi_a _ =>
                    cases lo with
                    | zero =>
                      cases hi with
                      | zero =>
                        cases st with
                        | zero =>
                          simp only at hchk
                          split at hchk
                          · next hcond =>
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                            rcases hcond with ⟨⟨⟨rfl, hr⟩, hlo_u⟩, hhi_u⟩
                            cases hchk; apply hfin _ rfl
                            rcases hva with ⟨rfl, hla, hha, _⟩
                            rcases hvb with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
                            have ha_all : a₁ = BitVec.allOnes 64 := by
                              apply BitVec.eq_of_toNat_eq
                              have h1 : (BitVec.allOnes 64).toNat = u64MaxNat := rfl
                              omega
                            have ho0 : off = 0 := by omega
                            subst ha_all; subst ho0
                            simp only [BitVec.add_zero]
                            exact ⟨hr, rfl, rfl⟩
                          · cases hchk
                        | succ _ => simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
                      | succ _ => simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
                    | succ _ => simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
                  | any | regCap _ _ =>
                    simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
                | ptr _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
              | hdr r lo hi st =>
                cases kb with
                | scal sb =>
                  cases sb with
                  | range a_lo a_hi _ =>
                    simp only at hchk
                    split at hchk
                    · next hcond =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                      rcases hcond with ⟨rfl, hr⟩
                      rcases hva with ⟨_, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
                      rcases hvb with ⟨rfl, ha_lo, ha_hi, _⟩
                      split at hchk
                      · next hble =>
                        cases hchk; apply hfin _ rfl
                        refine ⟨hr, off - b₁.toNat, by omega, by omega, ?_, by omega,
                          bv64_sub_ofNat_offset (by omega) _, bv64_sub_ofNat_offset (by omega) _⟩
                        split
                        · next heq =>
                          simp only [beq_iff_eq] at heq
                          have : off - b₁.toNat - (lo - a_hi) = off - lo := by omega
                          rw [this]; exact hdvd
                        · exact Nat.one_dvd _
                      · cases hchk; apply hfin _ rfl
                        refine ⟨hr, ?_⟩
                        rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
                        simp only [Placement.delta, BitVec.sub_eq_add_neg]; ac_rfl
                    · cases hchk
                  | any | regCap _ _ =>
                    simp only at hchk
                    split at hchk
                    · next hcond =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                      rcases hcond with ⟨rfl, hr⟩; cases hchk; apply hfin _ rfl
                      rcases hva with ⟨_, off, _, _, _, _, rfl, rfl⟩; rcases hvb with ⟨rfl, _⟩
                      refine ⟨hr, ?_⟩
                      rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
                      simp only [Placement.delta, BitVec.sub_eq_add_neg]; ac_rfl
                    · cases hchk
                | hdr r' lo₂ hi₂ st₂ =>
                  simp only at hchk
                  split at hchk
                  · next hcond =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨rfl, hr⟩, rfl⟩
                    rcases hva with ⟨_, o1, hlo1, hhi1, _, _, rfl, rfl⟩
                    rcases hvb with ⟨_, o2, hlo2, hhi2, _, _, rfl, rfl⟩
                    split at hchk
                    · next hsub_ok =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub_ok
                      cases hchk; apply hfin _ rfl
                      rw [bv64_sub_same_base, bv64_sub_same_base]
                      have hlt1 : o1 < 2 ^ 64 := by unfold u64ModNat at hsub_ok; omega
                      have hlt2 : o2 < 2 ^ 64 := by omega
                      have htn : (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2).toNat = o1 - o2 := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega)),
                          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
                      exact ⟨rfl, by omega, by omega, Nat.one_dvd _⟩
                    · cases hchk; apply hfin _ rfl
                      rw [bv64_sub_same_base, bv64_sub_same_base]; exact ⟨rfl, trivial⟩
                  · cases hchk
                | ptr r' b' =>
                  simp only at hchk
                  exact checkSubBits_ptrDiff_sound henv (ka := .hdr r lo hi st) (kb := .ptr r' b')
                    rfl rfl hva hvb hchk
                | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
              | ptr r bnd =>
                cases kb with
                | scal sb =>
                  cases bnd with
                  | bnd lo sl =>
                    cases sb with
                    | range _ b_hi _ =>
                      simp only at hchk
                      split at hchk
                      · next hcond =>
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        rcases hcond with ⟨rfl, hr⟩
                        rcases hva with ⟨_, _, off, hlo, hhi, rfl, rfl⟩
                        rcases hvb with ⟨rfl, _, hbh, _⟩
                        split at hchk
                        · next hok =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                          cases hchk; apply hfin _ rfl
                          exact ⟨hr, hok.2, off - b₁.toNat, by omega, by omega,
                            bv64_sub_ofNat_offset (by omega) _, bv64_sub_ofNat_offset (by omega) _⟩
                        · cases hchk; apply hfin _ rfl
                          refine ⟨hr, ?_⟩
                          rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
                          simp only [Placement.delta, BitVec.sub_eq_add_neg]; ac_rfl
                      · cases hchk
                    | any | regCap _ _ =>
                      simp only at hchk
                      split at hchk
                      · next hcond =>
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        rcases hcond with ⟨rfl, hr⟩; cases hchk; apply hfin _ rfl
                        rcases hva with ⟨_, _, off, _, _, rfl, rfl⟩; rcases hvb with ⟨rfl, _⟩
                        refine ⟨hr, ?_⟩
                        rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
                        simp only [Placement.delta, BitVec.sub_eq_add_neg]; ac_rfl
                      · cases hchk
                  | unbnd | strictInReg =>
                    simp only at hchk
                    split at hchk
                    · next hcond =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                      rcases hcond with ⟨rfl, hr⟩; cases hchk; apply hfin _ rfl
                      obtain ⟨_, ha2⟩ := ptrRegion?_sound (k := .ptr r _) rfl hva
                      rcases hvb with ⟨rfl, _⟩
                      rw [ha2]; refine ⟨hr, ?_⟩
                      simp only [BitVec.sub_eq_add_neg]; ac_rfl
                    · cases hchk
                | hdr r' lo₂ hi₂ st₂ =>
                  cases bnd with
                  | bnd lo sl =>
                    cases sl with
                    | zero =>
                      cases lo₂ with
                      | zero =>
                        cases hi₂ with
                        | zero =>
                          cases st₂ with
                          | zero =>
                            simp only at hchk
                            split at hchk
                            · next hcond =>
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                              rcases hcond with ⟨⟨rfl, hr⟩, rfl⟩; cases hchk; apply hfin _ rfl
                              rcases hva with ⟨_, _, off, hlo, hhi, rfl, rfl⟩
                              rcases hvb with ⟨_, o2, _, ho2, _, _, rfl, rfl⟩
                              have ho20 : o2 = 0 := by omega
                              subst ho20
                              have hz0 : BitVec.ofNat 64 0 = 0#64 := rfl
                              rw [hz0, BitVec.add_zero, BitVec.add_zero,
                                BitVec.add_comm (ρ₁.base r), BitVec.add_comm (ρ₂.base r),
                                BitVec.add_sub_cancel, BitVec.add_sub_cancel]
                              have hlt64 : off < 2 ^ 64 := by
                                have := hg.valid₁.fits r hr; omega
                              refine ⟨rfl, hr, ?_, ?_⟩ <;>
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] <;> omega
                            · cases hchk
                          | succ _ =>
                            simp only at hchk
                            exact checkSubBits_ptrDiff_sound henv (ka := .ptr r (.bnd lo 0))
                              (kb := .hdr r' 0 0 _) rfl rfl hva hvb hchk
                        | succ _ =>
                          simp only at hchk
                          exact checkSubBits_ptrDiff_sound henv (ka := .ptr r (.bnd lo 0))
                            (kb := .hdr r' 0 _ _) rfl rfl hva hvb hchk
                      | succ _ =>
                        simp only at hchk
                        exact checkSubBits_ptrDiff_sound henv (ka := .ptr r (.bnd lo 0))
                          (kb := .hdr r' _ _ _) rfl rfl hva hvb hchk
                    | succ _ =>
                      simp only at hchk
                      exact checkSubBits_ptrDiff_sound henv (ka := .ptr r (.bnd lo _))
                        (kb := .hdr r' _ _ _) rfl rfl hva hvb hchk
                  | unbnd | strictInReg =>
                    simp only at hchk
                    exact checkSubBits_ptrDiff_sound henv (ka := .ptr r _)
                      (kb := .hdr r' lo₂ hi₂ st₂) rfl rfl hva hvb hchk
                | ptr r' b' =>
                  simp only at hchk
                  exact checkSubBits_ptrDiff_sound henv (ka := .ptr r bnd) (kb := .ptr r' b')
                    rfl rfl hva hvb hchk
                | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
              | optPtr r bnd =>
                cases kb with
                | scal _ =>
                  simp only at hchk
                  split at hchk
                  · next hcond =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨rfl, hr⟩; cases hchk; apply hfin _ rfl
                    rcases hvb with ⟨rfl, _⟩
                    rcases hva with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
                    · exact ⟨hr, Or.inl rfl⟩
                    · refine ⟨hr, Or.inr ?_⟩
                      rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
                      simp only [Placement.delta, BitVec.sub_eq_add_neg]; ac_rfl
                  · cases hchk
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
              | optPtrOff r =>
                cases kb with
                | scal _ =>
                  simp only at hchk
                  split at hchk
                  · next hcond =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨rfl, hr⟩; cases hchk; apply hfin _ rfl
                    rcases hvb with ⟨rfl, _⟩
                    rcases hva with ⟨_, rfl | rfl⟩
                    · exact ⟨hr, Or.inl rfl⟩
                    · refine ⟨hr, Or.inr ?_⟩
                      simp only [BitVec.sub_eq_add_neg]; ac_rfl
                  · cases hchk
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk
              | wrapLimit _ =>
                cases kb <;> (simp only [ptrRegion?] at hchk; split at hchk <;> cases hchk)

private theorem checkAddBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.add (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.add (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.add (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, lift2, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none => rw [hai, hbi] at hchk; rcases va with ⟨ka, _, _⟩; cases ka <;> cases hchk
            | some vb =>
              rw [hai, hbi] at hchk
              have hva := (argInfo_sound henv hai ha1 ha2).1
              have hvb := (argInfo_sound henv hbi hb1 hb2).1
              rcases va with ⟨ka, _, _⟩; rcases vb with ⟨kb, _, _⟩
              dsimp only at hchk hva hvb
              have hptr : ∀ (ka' kb' : RKind),
                  ValRel cfg ρ₁ ρ₂ ka' (.bits n) a₁ a₂ →
                  ValRel cfg ρ₁ ρ₂ kb' (.bits n) b₁ b₂ →
                  (if (n != 64) = true then none
                   else match checkAddPtrScal cfg ka' kb' with
                   | some k => some [.ofKind k]
                   | none => (checkAddPtrScal cfg kb' ka').map fun k => [.ofKind k]) =
                    some vis →
                  vis.length = 1 ∧
                    RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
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
                  cases h1 : checkAddPtrScal cfg ka' kb' with
                  | some kr =>
                    rw [h1] at hc; cases hc
                    exact ⟨rfl, henv.push_ofKind (checkAddPtrScal_sound hg h1 ha' hb')⟩
                  | none =>
                    rw [h1] at hc
                    cases h2 : checkAddPtrScal cfg kb' ka' with
                    | none => rw [h2] at hc; cases hc
                    | some kr =>
                      rw [h2] at hc; cases hc
                      rw [BitVec.add_comm a₁ b₁, BitVec.add_comm a₂ b₂]
                      exact ⟨rfl, henv.push_ofKind (checkAddPtrScal_sound hg h2 hb' ha')⟩
              cases ka with
              | scal sa =>
                cases kb with
                | scal sb =>
                  cases hchk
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
                        have heq : (a₁ + b₁).toNat - (lo₁ + lo₂) =
                            (a₁.toNat - lo₁) + (b₁.toNat - lo₂) := by omega
                        rw [heq]
                        exact Nat.dvd_add
                          (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd1)
                          (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hd2)
                      · trivial
                    | any | regCap _ _ => trivial
                  | any | regCap _ _ => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  exact hptr (.scal sa) _ hva hvb hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                exact hptr _ kb hva hvb hchk

private theorem checkAndBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {n : Nat} {a b : Arg K (.bits n)} {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.and (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.and (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.and (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, lift2,
            Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none =>
              rw [hai, hbi] at hchk
              rcases va with ⟨ka, _, _⟩
              cases ka with
              | scal sa => cases sa <;> cases hchk
              | _ => cases hchk
            | some vb =>
              rw [hai, hbi] at hchk
              have hva := (argInfo_sound henv hai ha1 ha2).1
              have hvb := (argInfo_sound henv hbi hb1 hb2).1
              rcases va with ⟨ka, _, _⟩; rcases vb with ⟨kb, _, _⟩
              dsimp only at hchk hva hvb
              cases ka with
              | scal sa =>
                cases kb with
                | scal sb =>
                  cases hchk
                  rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
                  refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
                  have hle_l : (a₁ &&& b₁).toNat ≤ a₁.toNat := by
                    rw [BitVec.toNat_and]; exact Nat.and_le_left
                  have hle_r : (a₁ &&& b₁).toNat ≤ b₁.toNat := by
                    rw [BitVec.toNat_and]; exact Nat.and_le_right
                  cases sa with
                  | range lo₁ hi₁ _ =>
                    cases sb with
                    | range lo₂ hi₂ _ =>
                      dsimp only [ScalRel] at hsa hsb; dsimp only; split
                      · next heq =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq
                        have hae : a₁.toNat = lo₁ := by omega
                        have hbe : b₁.toNat = lo₂ := by omega
                        have htn : (a₁ &&& b₁).toNat = lo₁ &&& lo₂ := by
                          rw [BitVec.toNat_and, hae, hbe]
                        dsimp only [ScalRel]; rw [htn]
                        exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩
                      · dsimp only [ScalRel]
                        exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨by omega, by omega⟩, Nat.one_dvd _⟩
                    | regCap r _ =>
                      dsimp only [ScalRel] at hsa hsb; dsimp only; split
                      · next hn64 =>
                        simp only [beq_iff_eq] at hn64; subst hn64
                        dsimp only [ScalRel] at hsb ⊢
                        exact ⟨hsb.1, Nat.zero_le _, Nat.le_trans hle_r hsb.2.2⟩
                      · trivial
                    | any =>
                      dsimp only [ScalRel] at hsa ⊢
                      exact ⟨Nat.zero_le _, by omega, Nat.one_dvd _⟩
                  | regCap r _ =>
                    dsimp only [ScalRel] at hsa; dsimp only; split
                    · next hn64 =>
                      simp only [beq_iff_eq] at hn64; subst hn64
                      dsimp only [ScalRel] at hsa ⊢
                      exact ⟨hsa.1, Nat.zero_le _, Nat.le_trans hle_l hsa.2.2⟩
                    · trivial
                  | any =>
                    cases sb with
                    | regCap r _ =>
                      dsimp only [ScalRel] at hsb; dsimp only; split
                      · next hn64 =>
                        simp only [beq_iff_eq] at hn64; subst hn64
                        dsimp only [ScalRel] at hsb ⊢
                        exact ⟨hsb.1, Nat.zero_le _, Nat.le_trans hle_r hsb.2.2⟩
                      · trivial
                    | range _ hi _ =>
                      dsimp only [ScalRel] at hsb ⊢
                      exact ⟨Nat.zero_le _, by omega, Nat.one_dvd _⟩
                    | any => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  cases sa with
                  | range m m' _ =>
                    dsimp only at hchk
                    split at hchk
                    · next hcond =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨rfl, rfl⟩
                      cases hpm : checkAndPtrMask cfg _ m with
                      | none => rw [hpm] at hchk; cases hchk
                      | some kr =>
                        rw [hpm] at hchk; cases hchk
                        rcases hva with ⟨rfl, hlo, hhi, _⟩
                        rw [BitVec.and_comm a₁ b₁, BitVec.and_comm a₁ b₂]
                        exact ⟨rfl, henv.push_ofKind
                          (checkAndPtrMask_sound hg hpm hvb (by omega))⟩
                    · cases hchk
                  | any | regCap _ _ => dsimp only at hchk; cases hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                cases kb with
                | scal sb =>
                  cases sb with
                  | range m m' _ =>
                    dsimp only at hchk
                    split at hchk
                    · next hcond =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨rfl, rfl⟩
                      cases hpm : checkAndPtrMask cfg _ m with
                      | none => rw [hpm] at hchk; cases hchk
                      | some kr =>
                        rw [hpm] at hchk; cases hchk
                        rcases hvb with ⟨rfl, hlo, hhi, _⟩
                        exact ⟨rfl, henv.push_ofKind
                          (checkAndPtrMask_sound hg hpm hva (by omega))⟩
                    · cases hchk
                  | any | regCap _ _ => dsimp only at hchk; cases hchk
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ =>
                  dsimp only at hchk; cases hchk

private theorem checkShlBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.shl (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.shl (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.shl (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, lift2, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none => rw [hai, hbi] at hchk; rcases va with ⟨ka, _, _⟩; cases ka <;> cases hchk
            | some vb =>
              rw [hai, hbi] at hchk
              have hva := (argInfo_sound henv hai ha1 ha2).1
              have hvb := (argInfo_sound henv hbi hb1 hb2).1
              rcases va with ⟨ka, _, _⟩; rcases vb with ⟨kb, _, _⟩
              cases ka with
              | scal sa =>
                cases kb with
                | scal sb =>
                  cases hchk
                  rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
                  refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
                  cases sa with
                  | range lo hi st =>
                    cases sb with
                    | range k k' _ =>
                      dsimp only [ScalRel] at hsa hsb; dsimp only; split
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
                        dsimp only [ScalRel]; rw [hsh]
                        refine ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_le_mul_right _ hhi, ?_⟩
                        rw [← Nat.sub_mul]
                        exact Nat.mul_dvd_mul_right hdvd (2 ^ k)
                      · trivial
                    | any | regCap _ _ => trivial
                  | any | regCap _ _ => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

private theorem checkLshrBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.lshr (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.lshr (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.lshr (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, lift2, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none => rw [hai, hbi] at hchk; rcases va with ⟨ka, _, _⟩; cases ka <;> cases hchk
            | some vb =>
              rw [hai, hbi] at hchk
              have hva := (argInfo_sound henv hai ha1 ha2).1
              have hvb := (argInfo_sound henv hbi hb1 hb2).1
              rcases va with ⟨ka, _, _⟩; rcases vb with ⟨kb, _, _⟩
              cases ka with
              | scal sa =>
                cases kb with
                | scal sb =>
                  cases hchk
                  rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
                  refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
                  cases sa with
                  | range lo hi _ =>
                    cases sb with
                    | range k k' _ =>
                      dsimp only [ScalRel] at hsa hsb; dsimp only; split
                      · next hcond =>
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        rcases hcond with ⟨⟨rfl, hkn⟩, _⟩
                        rcases hsb with ⟨hbl, hbh, _⟩
                        have hbk : b₁.toNat = k := by omega
                        have hmod : b₁.toNat % n = k := by rw [hbk, Nat.mod_eq_of_lt hkn]
                        have hsh : (a₁ >>> (b₁.toNat % n)).toNat = a₁.toNat / 2 ^ k := by
                          rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                        dsimp only [ScalRel]; rw [hsh]
                        exact ⟨Nat.div_le_div_right hsa.1, Nat.div_le_div_right hsa.2.1,
                          Nat.one_dvd _⟩
                      · trivial
                    | any | regCap _ _ => trivial
                  | regCap r _ =>
                    cases sb with
                    | range k k' _ =>
                      dsimp only [ScalRel] at hsa hsb; dsimp only; split
                      · next hcond =>
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        rcases hcond with ⟨⟨rfl, hkn⟩, rfl⟩
                        dsimp only [ScalRel] at hsa hsb ⊢
                        rcases hsb with ⟨hbl, hbh, _⟩
                        have hbk : b₁.toNat = k := by omega
                        have hmod : b₁.toNat % 64 = k := by rw [hbk, Nat.mod_eq_of_lt hkn]
                        have hsh : (a₁ >>> (b₁.toNat % 64)).toNat = a₁.toNat / 2 ^ k := by
                          rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                        exact ⟨hsa.1, Nat.zero_le _, by
                          rw [hsh]; exact Nat.le_trans (Nat.div_le_self _ _) hsa.2.2⟩
                      · trivial
                    | any | regCap _ _ => trivial
                  | any => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

private theorem checkMulBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {a b : Arg K (.bits n)}
    {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.mul (.bits n)) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bits n]}
    (he₁ : evalOp vs₁ ⟨.mul (.bits n), (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.mul (.bits n), (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, lift2, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none => rw [hai, hbi] at hchk; rcases va with ⟨ka, _, _⟩; cases ka <;> cases hchk
            | some vb =>
              rw [hai, hbi] at hchk
              have hva := (argInfo_sound henv hai ha1 ha2).1
              have hvb := (argInfo_sound henv hbi hb1 hb2).1
              rcases va with ⟨ka, _, _⟩; rcases vb with ⟨kb, _, _⟩
              cases ka with
              | scal sa =>
                cases kb with
                | scal sb =>
                  cases hchk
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
                        have hle_m : a₁.toNat * b₁.toNat ≤ hi₁ * hi₂ :=
                          Nat.mul_le_mul hhi1 hhi2
                        have hge_m : lo₁ * lo₂ ≤ a₁.toNat * b₁.toNat :=
                          Nat.mul_le_mul hlo1 hlo2
                        have hmul : (a₁ * b₁).toNat = a₁.toNat * b₁.toNat := by
                          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
                        split
                        · next heq2 =>
                          simp only [beq_iff_eq] at heq2
                          have hb_eq : b₁.toNat = lo₂ := by omega
                          refine ⟨by omega, by omega, ?_⟩
                          rw [hmul, hb_eq, ← Nat.sub_mul]
                          exact Nat.mul_dvd_mul_right hd1 lo₂
                        · split
                          · next heq1 =>
                            simp only [beq_iff_eq] at heq1
                            have ha_eq : a₁.toNat = lo₁ := by omega
                            refine ⟨by omega, by omega, ?_⟩
                            rw [hmul, ha_eq, ← Nat.mul_sub]
                            exact Nat.mul_dvd_mul_left lo₁ hd2
                          · exact ⟨by omega, by omega, Nat.one_dvd _⟩
                      · trivial
                    | any | regCap _ _ => trivial
                  | any | regCap _ _ => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

private theorem checkCmpBool_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {o : CmpOp} {a b : Arg K .bool}
    {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.cmp o .bool .bool rfl) (a, b, ()) = some vis)
    {r₁ r₂ : Tup Val [.bool]}
    (he₁ : evalOp vs₁ ⟨.cmp o .bool .bool rfl, (a, b, ())⟩ = some r₁)
    (he₂ : evalOp vs₂ ⟨.cmp o .bool .bool rfl, (a, b, ())⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  dsimp only [evalOp, evalArgs] at he₁ he₂
  cases ha1 : evalArg vs₁ a with
  | none => rw [ha1] at he₁; cases he₁
  | some a₁ =>
    cases hb1 : evalArg vs₁ b with
    | none => rw [ha1, hb1] at he₁; cases he₁
    | some b₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        cases hb2 : evalArg vs₂ b with
        | none => rw [ha2, hb2] at he₂; cases he₂
        | some b₂ =>
          rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, liftCmp, cast_eq, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env .bool a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env .bool b with
            | none => rw [hai, hbi] at hchk; cases hchk
            | some vb =>
              rw [hai, hbi] at hchk; dsimp only at hchk
              split at hchk
              · next hcond =>
                simp only [Bool.and_eq_true] at hcond
                cases hchk
                obtain ⟨hva, _, hbra⟩ := argInfo_sound henv hai ha1 ha2
                obtain ⟨hvb, _, hbrb⟩ := argInfo_sound henv hbi hb1 hb2
                have hea : a₁ = a₂ := by
                  cases hk : va.kind <;> rw [hk] at hcond hva <;> simp [RKind.isScal] at hcond
                  exact hva.1
                have heb : b₁ = b₂ := by
                  cases hk : vb.kind <;> rw [hk] at hcond hvb <;> simp [RKind.isScal] at hcond
                  exact hvb.1
                subst hea; subst heb
                obtain ⟨hat, haf⟩ := hbra rfl
                obtain ⟨hbt, hbf⟩ := hbrb rfl
                simp only [cast_eq] at hat haf hbt hbf
                have hnoRef : ∀ (vi' : VarInfo), vi' = .ofKind (.scal .any) →
                    ([vi']).length = 1 ∧
                      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv [vi'])
                        (pushTup (as := [.bool]) (o.evalBool a₁ b₁, ()) vs₁)
                        (pushTup (as := [.bool]) (o.evalBool a₁ b₁, ()) vs₂) := by
                  intro _ rfl
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
                cases a with
                | var _ =>
                  cases b with
                  | var _ => cases o <;> exact hnoRef _ rfl
                  | imm bv =>
                    dsimp only [evalArg] at hb1; cases hb1
                    cases b₁ <;> cases o <;> try exact hnoRef _ rfl
                    all_goals
                      refine ⟨rfl, henv.push ⟨rfl, trivial⟩ (fun _ => ?_)⟩
                      simp only [cast_eq]
                      exact ⟨fun hres ref href => by
                          cases a₁ <;> simp [CmpOp.evalBool] at hres <;>
                            first | exact hat rfl ref href | exact haf rfl ref href,
                        fun hres ref href => by
                          cases a₁ <;> simp [CmpOp.evalBool] at hres <;>
                            first | exact hat rfl ref href | exact haf rfl ref href⟩
                | imm av =>
                  dsimp only [evalArg] at ha1; cases ha1
                  cases b with
                  | imm _ => cases a₁ <;> cases o <;> exact hnoRef _ rfl
                  | var _ =>
                    cases a₁ <;> cases o <;> try exact hnoRef _ rfl
                    all_goals
                      refine ⟨rfl, henv.push ⟨rfl, trivial⟩ (fun _ => ?_)⟩
                      simp only [cast_eq]
                      exact ⟨fun hres ref href => by
                          cases b₁ <;> simp [CmpOp.evalBool] at hres <;>
                            first | exact hbt rfl ref href | exact hbf rfl ref href,
                        fun hres ref href => by
                          cases b₁ <;> simp [CmpOp.evalBool] at hres <;>
                            first | exact hbt rfl ref href | exact hbf rfl ref href⟩
              · cases hchk

/-! ## 3. Main Operation Soundness (`checkOpCode_sound` & `checkOp_sound`) -/

theorem checkOpCode_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {sig rs : List Ty} (code : OpCode sig rs) (args : Tup (Arg K) sig) {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env code args = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ ⟨code, args⟩ = some r₁) (he₂ : evalOp vs₂ ⟨code, args⟩ = some r₂) :
    vis.length = rs.length ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  have hfallback : ∀ (hscal : checkAllScalArgs nv env args = true),
      vis = rs.map (fun _ => .ofKind (.scal .any)) →
      vis.length = rs.length ∧
        RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
          (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
    intro hscal rfl
    dsimp only [evalOp] at he₁ he₂
    cases ha1 : evalArgs vs₁ args with
    | none => rw [ha1] at he₁; cases he₁
    | some va1 =>
      cases ha2 : evalArgs vs₂ args with
      | none => rw [ha2] at he₂; cases he₂
      | some va2 =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some] at he₁ he₂
        have heq := checkAllScalArgs_sound henv hscal ha1 ha2
        subst heq
        rw [he₁, Option.some.injEq] at he₂
        subst he₂
        exact ⟨List.length_map _, RelocEnvRel.pushVarInfos_ofKind henv⟩
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Option.some.injEq]
          at he₁ he₂
        subst he₁; subst he₂
        dsimp only [checkOpCode] at hchk
        cases hai : argInfo nv env t a with
        | none => rw [hai] at hchk; cases hchk
        | some vi =>
          rw [hai] at hchk; cases hchk
          obtain ⟨hval, _, hrefs⟩ := argInfo_sound henv hai ha1 ha2
          exact ⟨rfl, henv.push hval hrefs⟩
  | not t =>
    cases t with
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [evalOp, evalArgs] at he₁ he₂
      cases ha1 : evalArg vs₁ a with
      | none => rw [ha1] at he₁; cases he₁
      | some a₁ =>
        cases ha2 : evalArg vs₂ a with
        | none => rw [ha2] at he₂; cases he₂
        | some a₂ =>
          rw [ha1] at he₁; rw [ha2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, lift1,
            Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env .bool a with
          | none => rw [hai] at hchk; cases hchk
          | some vi =>
            rw [hai] at hchk; dsimp only at hchk; split at hchk
            · next hsc =>
              cases hchk
              obtain ⟨hval, _, hrefs⟩ := argInfo_sound henv hai ha1 ha2
              have heq : a₁ = a₂ := by
                cases hk : vi.kind <;> rw [hk] at hsc hval <;> simp [RKind.isScal] at hsc
                exact hval.1
              subst heq
              refine ⟨rfl, henv.push ⟨rfl, trivial⟩ (fun _ => ?_)⟩
              obtain ⟨ht, hf⟩ := hrefs rfl
              simp only [cast_eq] at ht hf ⊢
              exact ⟨fun hnt => hf (by cases a₁ <;> simp_all),
                fun hnf => ht (by cases a₁ <;> simp_all)⟩
            · cases hchk
    | bits _ | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases hc1 : evalArg vs₁ c with
    | none => rw [hc1] at he₁; cases he₁
    | some c₁ =>
      cases ha1 : evalArg vs₁ a with
      | none => rw [hc1, ha1] at he₁; cases he₁
      | some a₁ =>
        cases hb1 : evalArg vs₁ b with
        | none => rw [hc1, ha1, hb1] at he₁; cases he₁
        | some b₁ =>
          cases hc2 : evalArg vs₂ c with
          | none => rw [hc2] at he₂; cases he₂
          | some c₂ =>
            cases ha2 : evalArg vs₂ a with
            | none => rw [hc2, ha2] at he₂; cases he₂
            | some a₂ =>
              cases hb2 : evalArg vs₂ b with
              | none => rw [hc2, ha2, hb2] at he₂; cases he₂
              | some b₂ =>
                rw [hc1, ha1, hb1] at he₁; rw [hc2, ha2, hb2] at he₂
                simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?,
                  Option.some.injEq] at he₁ he₂
                subst he₁; subst he₂
                dsimp only [checkOpCode] at hchk
                cases hci : argInfo nv env .bool c with
                | none => rw [hci] at hchk; cases hchk
                | some vc =>
                  cases hai : argInfo nv env t a with
                  | none => rw [hci, hai] at hchk; cases hchk
                  | some va =>
                    cases hbi : argInfo nv env t b with
                    | none => rw [hci, hai, hbi] at hchk; cases hchk
                    | some vb =>
                      rw [hci, hai, hbi] at hchk; dsimp only at hchk
                      split at hchk
                      · next hsc =>
                        cases hj : va.kind.join vb.kind with
                        | none => rw [hj] at hchk; cases hchk
                        | some kj =>
                          rw [hj] at hchk; cases hchk
                          have hvc := (argInfo_sound henv hci hc1 hc2).1
                          have hc_eq : c₁ = c₂ := by
                            cases hk : vc.kind <;> rw [hk] at hsc hvc <;>
                              simp [RKind.isScal] at hsc
                            exact hvc.1
                          subst hc_eq
                          have hva := (argInfo_sound henv hai ha1 ha2).1
                          have hvb := (argInfo_sound henv hbi hb1 hb2).1
                          have hsel : ValRel cfg ρ₁ ρ₂ kj t
                              (if c₁ then a₁ else b₁) (if c₁ then a₂ else b₂) := by
                            cases c₁
                            · exact (ValRel.join_sound hj hva hvb).2
                            · exact (ValRel.join_sound hj hva hvb).1
                          exact ⟨rfl, henv.push_ofKind hsel⟩
                      · cases hchk
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?] at he₁ he₂
        dsimp only [checkOpCode] at hchk
        split at hchk
        · next hle =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          have htoNat : (a₁.setWidth n).toNat = a₁.toNat := by
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt (Nat.pow_le_pow_right (by decide) hle))]
          cases hai : argInfo nv env (.bits m) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            rw [hai] at hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            rcases va with ⟨ka, _, _⟩
            cases ka with
            | scal sa =>
              rcases hva with ⟨rfl, hsa⟩
              cases sa with
              | range lo hi st =>
                cases hchk
                exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp [ScalRel]; rw [htoNat]; exact hsa⟩⟩
              | any | regCap _ _ =>
                simp only at hchk
                split at hchk
                · next hm63 =>
                  cases hchk
                  have hlt := a₁.isLt
                  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, by
                    dsimp [ScalRel]; rw [htoNat]
                    exact ⟨Nat.zero_le _, by omega, Nat.one_dvd _⟩⟩⟩
                · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
            | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk
        · cases hchk
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?] at he₁ he₂
        dsimp only [checkOpCode] at hchk
        split at hchk
        · next hle =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          cases hai : argInfo nv env (.bits m) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            rw [hai] at hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            rcases va with ⟨ka, _, _⟩
            cases ka with
            | scal sa =>
              rcases hva with ⟨rfl, hsa⟩
              have hbd_n : (a₁.setWidth n).toNat ≤ 2 ^ n - 1 := by
                have hlt := (a₁.setWidth n).isLt
                have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide); omega
              cases sa with
              | range lo hi st =>
                simp only at hchk
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  cases hchk
                  have htn : (a₁.setWidth n).toNat = a₁.toNat := by
                    dsimp only [ScalRel] at hsa
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp [ScalRel]; rw [htn]; exact hsa⟩⟩
                · split at hchk
                  · cases hchk
                    exact ⟨rfl, henv.push_ofKind ⟨rfl, Nat.zero_le _, hbd_n, Nat.one_dvd _⟩⟩
                  · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
              | any | regCap _ _ =>
                simp only at hchk
                split at hchk
                · cases hchk
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, Nat.zero_le _, hbd_n, Nat.one_dvd _⟩⟩
                · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
            | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk
        · cases hchk
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?,
          Option.some.injEq] at he₁ he₂
        subst he₁; subst he₂
        dsimp only [checkOpCode] at hchk
        cases hai : argInfo nv env .bool a with
        | none => rw [hai] at hchk; cases hchk
        | some va =>
          rw [hai] at hchk; dsimp only at hchk; split at hchk
          · next hsc =>
            cases hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            have heq : a₁ = a₂ := by
              cases hk : va.kind <;> rw [hk] at hsc hva <;> simp [RKind.isScal] at hsc
              exact hva.1
            subst heq
            refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
            split
            · next hn1 =>
              have hpow : 2 ≤ 2 ^ n := by
                have := Nat.pow_le_pow_right (n := 2) (by decide) hn1; simpa using this
              have hlt : a₁.toNat < 2 ^ n := by cases a₁ <;> simp <;> omega
              dsimp only [ScalRel]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              exact ⟨Nat.zero_le _, by cases a₁ <;> simp, Nat.one_dvd _⟩
            · trivial
          · cases hchk
  | shl t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkShlBits_sound henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | lshr t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkLshrBits_sound henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | mul t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkMulBits_sound henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | and t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkAndBits_sound hg henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | add t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkAddBits_sound hg henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | sub t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkSubBits_sound hg henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | cmp o t m hm =>
    subst hm
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [evalOp, evalArgs] at he₁ he₂
      cases ha1 : evalArg vs₁ a with
      | none => rw [ha1] at he₁; cases he₁
      | some a₁ =>
        cases hb1 : evalArg vs₁ b with
        | none => rw [ha1, hb1] at he₁; cases he₁
        | some b₁ =>
          cases ha2 : evalArg vs₂ a with
          | none => rw [ha2] at he₂; cases he₂
          | some a₂ =>
            cases hb2 : evalArg vs₂ b with
            | none => rw [ha2, hb2] at he₂; cases he₂
            | some b₂ =>
              rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
              simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
                Bool.false_eq_true, ↓reduceIte, liftCmp, cast_eq, Option.some.injEq] at he₁ he₂
              subst he₁; subst he₂
              dsimp only [checkOpCode] at hchk
              cases hai : argInfo nv env (.bits n) a with
              | none => rw [hai] at hchk; cases hchk
              | some va =>
                cases hbi : argInfo nv env (.bits n) b with
                | none => rw [hai, hbi] at hchk; cases hchk
                | some vb =>
                  rw [hai, hbi] at hchk; dsimp only at hchk
                  cases hcb : checkCmpBits cfg n o (argLevel? nv a) (argLevel? nv b)
                      va.kind vb.kind with
                  | none => rw [hcb] at hchk; cases hchk
                  | some vi =>
                    rw [hcb] at hchk; cases hchk
                    obtain ⟨hva, hla, _⟩ := argInfo_sound henv hai ha1 ha2
                    obtain ⟨hvb, hlb, _⟩ := argInfo_sound henv hbi hb1 hb2
                    obtain ⟨hv, htr, hfl⟩ := checkCmpBits_sound hg hcb hva hvb hla hlb
                    exact ⟨rfl, henv.push hv (fun _ => ⟨htr, hfl⟩)⟩
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      exact checkCmpBool_sound henv hchk he₁ he₂
    | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | neg _ | or _ | xor _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
  | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _ | sext _ _
  | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
  | udiv0 _ | sdiv0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ =>
    dsimp only [checkOpCode] at hchk
    split at hchk
    · next hsc => cases hchk; exact hfallback hsc rfl
    · cases hchk

/-- Soundness of `checkOp`: preserves `RelocEnvRel` after pushing operation outputs onto both
stacks. -/
theorem checkOp_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {rs : List Ty} (op : Op K rs) {vis : List VarInfo}
    (hchk : checkOp cfg nv env op = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ op = some r₁) (he₂ : evalOp vs₂ op = some r₂) :
    vis.length = rs.length ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  unfold checkOp at hchk
  split at hchk
  · cases hchk
  · exact checkOpCode_sound hg henv op.code op.args hchk he₁ he₂

end

end LeanQbe.T

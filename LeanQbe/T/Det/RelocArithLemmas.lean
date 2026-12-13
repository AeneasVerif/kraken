/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCmpLemmas
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Relocatable-IR Arithmetic & Boolean Operation Soundness (`RelocArithLemmas`)

Per-`OpCode` soundness helpers for `sub`, `add`, `and`, `shl`, `lshr`, `mul`, and boolean `cmp`
over `ValidPair`, consumed by `RelocOpLemmas.lean`.
-/

namespace LeanQbe.T

public section

/-! ## 1. BitVec Subtraction & Scalar Monotonicity Helpers -/

open scoped LeanQbe.T.DetGrind

private theorem bv64_sub_ofNat_offset {off : Nat} {b : BitVec 64} (hle : b.toNat ≤ off)
    (base : BitVec 64) :
    base + BitVec.ofNat 64 off - b = base + BitVec.ofNat 64 (off - b.toNat) := by
  wnf_omega

private theorem bv64_sub_same_base (base a b : BitVec 64) :
    (base + a) - (base + b) = a - b := by
  wnf_omega

private theorem ScalRel.zero_lo_of_le {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {n : Nat}
    {v v' : BitVec n} (hle : v'.toNat ≤ v.toNat) :
    (∀ {r lo}, ScalRel cfg ρ₁ ρ₂ (.regCap r lo) (.bits n) v →
      ScalRel cfg ρ₁ ρ₂ (if n == 64 then .regCap r 0 else .any) (.bits n) v') ∧
    (∀ {lo}, ScalRel cfg ρ₁ ρ₂ (.totalCap lo) (.bits n) v →
      ScalRel cfg ρ₁ ρ₂ (if n == 64 then .totalCap 0 else .any) (.bits n) v') ∧
    (∀ {r lo}, ScalRel cfg ρ₁ ρ₂ (.baseCap r lo) (.bits n) v →
      ScalRel cfg ρ₁ ρ₂ (if n == 64 then .baseCap r 0 else .any) (.bits n) v') ∧
    (∀ {lo hi st}, ScalRel cfg ρ₁ ρ₂ (.range lo hi st) (.bits n) v →
      ScalRel cfg ρ₁ ρ₂ (.range 0 hi 1) (.bits n) v') := by
  refine ⟨fun {r lo} h => ?_, fun {lo} h => ?_, fun {r lo} h => ?_, fun h => ?_⟩
  · by_cases hn : n = 64
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨h.1, Nat.zero_le _, Nat.le_trans hle h.2.2⟩
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
  · by_cases hn : n = 64
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
      rcases h with ⟨_, htot, hf1, hf2⟩
      exact ⟨Nat.zero_le _, Nat.le_trans hle htot,
        fun r hr => by have := hf1 r hr; omega, fun r hr => by have := hf2 r hr; omega⟩
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
  · by_cases hn : n = 64
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte]
      rcases h with ⟨hr, _, htot, hf1, hf2⟩
      exact ⟨hr, Nat.zero_le _, Nat.le_trans hle htot, by omega, by omega⟩
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte]; trivial
  · exact ⟨Nat.zero_le _, Nat.le_trans hle h.2.1, Nat.one_dvd _⟩

private theorem checkSubBits_ptrDiff_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {n : Nat} {ka kb : RKind}
    {a₁ b₁ a₂ b₂ : BitVec n} {vis : List VarInfo}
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
  peel1 hchk => _ hn64; simp only [beq_iff_eq] at hn64; subst hn64
  peel1 hchk => r₁ hpa; peel1 hchk => r₂ hpb; peel1 hchk => _ hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨_, rfl⟩; rcases hchk with ⟨rfl⟩
  rw [(ptrRegion?_sound hpa hva).2, (ptrRegion?_sound hpb hvb).2]
  exact ⟨rfl, henv.push_ofKind ⟨(DetGrind.bv64_sub_cancel_delta).symm, trivial⟩⟩

/-! ## 2. Per-OpCode Bitwise / Arithmetic / Boolean Soundness Helpers -/

theorem checkSubBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  have hfin : ∀ k, vis = [.ofKind k] →
      ValRel cfg ρ₁ ρ₂ k (.bits n) (a₁ - b₁) (a₂ - b₂) →
      vis.length = 1 ∧
        RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
          (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
          (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
    intro k rfl hv; exact ⟨rfl, henv.push_ofKind hv⟩
  have hshift_sub : ∀ {r : RegionId} {x₁ x₂ y₁ y₂ : BitVec 64}
      (hr : r < cfg.numRegions) (off : Nat),
      x₁ = ρ₁.base r + BitVec.ofNat 64 off → x₂ = ρ₂.base r + BitVec.ofNat 64 off → y₁ = y₂ →
      ValRel cfg ρ₁ ρ₂ (.ptr r .unbnd) i64 (x₁ - y₁) (x₂ - y₂) := by
    rintro r _ _ _ _ hr off rfl rfl rfl
    refine ⟨hr, ?_⟩
    rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
    simp only [Placement.delta, BitVec.sub_eq_add_neg]; ac_rfl
  peel1 hchk => va hai
  cases hbi : argInfo nv env (.bits n) b with
  | none =>
    rw [hbi] at hchk; rcases va with ⟨ka, _, _, _⟩
    cases ka <;> (try cases ‹PtrBnd›) <;> (try cases ‹ScalInfo›) <;> cases hchk
  | some vb =>
    rw [hbi] at hchk
    have hva := (argInfo_sound henv hai ha1 ha2).1
    have hvb := (argInfo_sound henv hbi hb1 hb2).1
    rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
    dsimp only at hchk hva hvb
    cases ka with
    | scal sa =>
      cases kb with
      | scal sb =>
        cases hchk
        rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
        apply hfin _ rfl; refine ⟨rfl, ?_⟩
        cases sa with
        | range lo₁ hi₁ s₁ =>
          cases sb with
          | range lo₂ hi₂ _ =>
            dsimp only [ScalRel] at hsa hsb; dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hsa with ⟨hlo1, hhi1, hd1⟩; rcases hsb with ⟨hlo2, hhi2, _⟩
              have hsub : (a₁ - b₁).toNat = a₁.toNat - b₁.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
              refine ⟨by omega, by omega, ?_⟩
              split
              · next heq =>
                simp only [beq_iff_eq] at heq
                rw [show (a₁ - b₁).toNat - (lo₁ - hi₂) = a₁.toNat - lo₁ by omega]; exact hd1
              · exact Nat.one_dvd _
          | totalCap _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨rfl, hlo_u⟩, hhi_u⟩
              rcases hsa with ⟨hlo1, hhi1, _⟩; rcases hsb with ⟨_, htot, hf1, hf2⟩
              have hb_le : b₁.toNat ≤ a₁.toNat := by
                have := b₁.isLt; unfold u64MaxNat at hlo_u hhi_u; omega
              exact ⟨b₁.toNat, htot,
                (by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hb_le)]
                  unfold u64MaxNat at hlo_u hhi_u; omega),
                hf1, hf2⟩
          | baseCap r _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨rfl, hlo_u⟩, hhi_u⟩
              rcases hsa with ⟨hlo1, hhi1, _⟩; rcases hsb with ⟨hr, _, htot, hf1, hf2⟩
              have hb_le : b₁.toNat ≤ a₁.toNat := by
                have := b₁.isLt; unfold u64MaxNat at hlo_u hhi_u; omega
              exact ⟨hr, b₁.toNat, htot,
                (by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hb_le)]
                  unfold u64MaxNat at hlo_u hhi_u; omega),
                hf1, hf2⟩
          | any | regCap _ _ | invTotalCap | invBaseCap _ => trivial
        | regCap r lo =>
          cases sb with
          | range _ hi₂ _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases hcond with ⟨rfl, hle⟩
              rcases hsa with ⟨hr, hlo, hhi⟩; rcases hsb with ⟨_, hhi2, _⟩
              have := BitVec.toNat_sub_of_le (x := a₁) (y := b₁) (BitVec.le_def.mpr (by omega))
              exact ⟨hr, by omega, by omega⟩
          | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
        | totalCap lo =>
          cases sb with
          | range _ hi₂ _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases hcond with ⟨rfl, hle⟩
              rcases hsa with ⟨hlo, htot, hf1, hf2⟩; rcases hsb with ⟨_, hhi2, _⟩
              have := BitVec.toNat_sub_of_le (x := a₁) (y := b₁) (BitVec.le_def.mpr (by omega))
              exact ⟨by omega, by omega, fun r hr => by have := hf1 r hr; omega,
                fun r hr => by have := hf2 r hr; omega⟩
          | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
        | baseCap r lo =>
          cases sb with
          | range _ hi₂ _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases hcond with ⟨rfl, hle⟩
              rcases hsa with ⟨hr, hlo, htot, hf1, hf2⟩; rcases hsb with ⟨_, hhi2, _⟩
              have := BitVec.toNat_sub_of_le (x := a₁) (y := b₁) (BitVec.le_def.mpr (by omega))
              exact ⟨hr, by omega, by omega, by omega, by omega⟩
          | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
        | any | invTotalCap | invBaseCap _ => trivial
      | hdr r lo hi st =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            cases st with
            | zero =>
              cases sa with
              | range lo₁ hi₁ _ =>
                change (if (n == 64 && decide (r < cfg.numRegions) &&
                    lo₁ == u64MaxNat && hi₁ == u64MaxNat) = true then
                  some [.ofKind (.wrapLimit r)] else none) = some vis at hchk
                peel1 hchk => _ hcond; rcases hchk with ⟨rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨rfl, hr⟩, hlo_u⟩, hhi_u⟩
                rcases hva with ⟨rfl, hla, hha, _⟩
                rcases hvb with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
                obtain rfl : a₁ = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by
                  have : (BitVec.allOnes 64).toNat = u64MaxNat := rfl; omega)
                obtain rfl : off = 0 := by omega
                have hz0 : BitVec.ofNat 64 0 = 0#64 := rfl
                apply hfin _ rfl; rw [hz0, BitVec.add_zero, BitVec.add_zero]; exact ⟨hr, rfl, rfl⟩
              | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
                exact checkSubBits_ptrDiff_sound henv hva hvb hchk
            | succ _ => cases sa <;> exact checkSubBits_ptrDiff_sound henv hva hvb hchk
          | succ _ => cases sa <;> exact checkSubBits_ptrDiff_sound henv hva hvb hchk
        | succ _ => cases sa <;> exact checkSubBits_ptrDiff_sound henv hva hvb hchk
      | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        exact checkSubBits_ptrDiff_sound henv hva hvb hchk
    | hdr r lo hi step =>
      cases kb with
      | scal sb =>
        cases sb with
        | range a_lo b_hi _ =>
          change (if (n == 64 && decide (r < cfg.numRegions)) = true then
            if b_hi ≤ lo then
              some [.ofKind (.hdr r (lo - b_hi) (hi - a_lo) (if a_lo == b_hi then step else 1))]
            else some [.ofKind (.ptr r .unbnd)] else none) = some vis at hchk
          peel1 hchk => _ hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hr⟩
          rcases hva with ⟨_, off, hlo, hhi, hdvd, hoff_sl, ha1_eq, ha2_eq⟩
          rcases hvb with ⟨hb_eq, ha_lo, ha_hi, _⟩
          split at hchk <;> rcases hchk with ⟨rfl⟩
          · subst ha1_eq; subst ha2_eq; subst hb_eq; apply hfin _ rfl
            refine ⟨hr, off - b₁.toNat, by omega, by omega, ?_, by omega,
              bv64_sub_ofNat_offset (by omega) _, bv64_sub_ofNat_offset (by omega) _⟩
            split
            · next heq =>
              simp only [beq_iff_eq] at heq
              obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by omega⟩
            · exact Nat.one_dvd _
          · exact hfin _ rfl (hshift_sub hr off ha1_eq ha2_eq hb_eq)
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
          change (if (n == 64 && decide (r < cfg.numRegions)) = true then
            some [.ofKind (.ptr r .unbnd)] else none) = some vis at hchk
          peel1 hchk => _ hcond; rcases hchk with ⟨rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hr⟩
          rcases hva with ⟨_, off, _, _, _, _, ha1_eq, ha2_eq⟩
          exact hfin _ rfl (hshift_sub hr off ha1_eq ha2_eq hvb.1)
      | hdr r' lo₂ hi₂ _ =>
        change (if (n == 64 && decide (r < cfg.numRegions) && r == r') = true then
          if (decide (hi₂ ≤ lo) && decide (hi < u64ModNat)) = true then
            some [.ofKind (.scal (.range (lo - hi₂) (hi - lo₂) 1))]
          else some [.ofKind (.scal .any)] else none) = some vis at hchk
        peel1 hchk => _ hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨rfl, hr⟩, rfl⟩
        rcases hva with ⟨_, o1, hlo1, hhi1, _, _, rfl, rfl⟩
        rcases hvb with ⟨_, o2, hlo2, hhi2, _, _, rfl, rfl⟩
        split at hchk <;> rcases hchk with ⟨rfl⟩
        · next hsub_ok =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub_ok
          apply hfin _ rfl
          rw [bv64_sub_same_base, bv64_sub_same_base]
          have hlt1 : o1 < 2 ^ 64 := by unfold u64ModNat at hsub_ok; omega
          have hlt2 : o2 < 2 ^ 64 := by omega
          have htn : (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2).toNat = o1 - o2 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega)),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
          exact ⟨rfl, by omega, by omega, Nat.one_dvd _⟩
        · apply hfin _ rfl; rw [bv64_sub_same_base, bv64_sub_same_base]; exact ⟨rfl, trivial⟩
      | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        exact checkSubBits_ptrDiff_sound henv hva hvb hchk
    | ptr r bnd =>
      cases kb with
      | scal sb =>
        have hptr_scal :
            (if (n == 64 && decide (r < cfg.numRegions)) = true then some [.ofKind (.ptr r .unbnd)]
             else none) = some vis →
            vis.length = 1 ∧
              RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
                (pushTup (as := [.bits n]) (a₁ - b₁, ()) vs₁)
                (pushTup (as := [.bits n]) (a₂ - b₂, ()) vs₂) := by
          intro hc
          peel1 hc => _ hcond; rcases hc with ⟨rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hr⟩
          obtain ⟨_, ha2_eq⟩ := ptrRegion?_sound (k := .ptr r bnd) rfl hva
          rcases hvb with ⟨rfl, _⟩
          exact hfin _ rfl ⟨hr, by rw [ha2_eq]; simp only [BitVec.sub_eq_add_neg]; ac_rfl⟩
        cases bnd with
        | bnd lo sl =>
          cases sb with
          | range _ b_hi _ =>
            change (if (n == 64 && decide (r < cfg.numRegions)) = true then
              if (decide (b_hi ≤ lo) && decide (sl ≤ relocSlack)) = true then
                some [.ofKind (.ptr r (.bnd (lo - b_hi) sl))]
              else some [.ofKind (.ptr r .unbnd)] else none) = some vis at hchk
            peel1 hchk => _ hcond
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨rfl, hr⟩
            rcases hva with ⟨_, _, off, hlo, hhi, ha1_eq, ha2_eq⟩
            rcases hvb with ⟨hb_eq, _, hbh, _⟩
            split at hchk <;> rcases hchk with ⟨rfl⟩
            · next hok =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              subst ha1_eq; subst ha2_eq; subst hb_eq
              exact hfin _ rfl ⟨hr, hok.2, off - b₁.toNat, by omega, by omega,
                bv64_sub_ofNat_offset (by omega) _, bv64_sub_ofNat_offset (by omega) _⟩
            · exact hfin _ rfl (hshift_sub hr off ha1_eq ha2_eq hb_eq)
          | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
            exact hptr_scal hchk
        | unbnd | strictInReg => exact hptr_scal hchk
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
                  change (if (n == 64 && decide (r < cfg.numRegions) && r == r') = true then
                    some [.ofKind (.scal (.regCap r lo))] else none) = some vis at hchk
                  peel1 hchk => _ hcond; rcases hchk with ⟨rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                  rcases hcond with ⟨⟨rfl, hr⟩, rfl⟩
                  rcases hva with ⟨_, _, off, hlo, hhi, rfl, rfl⟩
                  rcases hvb with ⟨_, o2, _, ho2, _, _, rfl, rfl⟩
                  obtain rfl : o2 = 0 := by omega
                  apply hfin _ rfl
                  have hz0 : BitVec.ofNat 64 0 = 0#64 := rfl
                  rw [hz0, BitVec.add_zero, BitVec.add_zero, BitVec.add_comm (ρ₁.base _),
                    BitVec.add_comm (ρ₂.base _), BitVec.add_sub_cancel, BitVec.add_sub_cancel]
                  have hlt64 : off < 2 ^ 64 := by have := hvp.valid₁.fits _ hr; omega
                  refine ⟨rfl, hr, ?_, ?_⟩ <;>
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] <;> omega
                | succ _ => exact checkSubBits_ptrDiff_sound henv hva hvb hchk
              | succ _ => exact checkSubBits_ptrDiff_sound henv hva hvb hchk
            | succ _ => exact checkSubBits_ptrDiff_sound henv hva hvb hchk
          | succ _ =>
            cases lo₂ <;> (try cases hi₂) <;> (try cases st₂) <;>
              exact checkSubBits_ptrDiff_sound henv hva hvb hchk
        | unbnd | strictInReg => exact checkSubBits_ptrDiff_sound henv hva hvb hchk
      | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        cases bnd <;> exact checkSubBits_ptrDiff_sound henv hva hvb hchk
    | optPtr r _ =>
      cases kb with
      | scal _ =>
        change (if (n == 64 && decide (r < cfg.numRegions)) = true then
          some [.ofKind (.optPtrOff r)] else none) = some vis at hchk
        peel1 hchk => _ hcond; rcases hchk with ⟨rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hr⟩; rcases hvb with ⟨rfl, _⟩
        apply hfin _ rfl
        rcases hva with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, ha1_eq, ha2_eq⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (hshift_sub hr off ha1_eq ha2_eq rfl).2⟩
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        exact checkSubBits_ptrDiff_sound henv hva hvb hchk
    | optHdr r off =>
      cases kb with
      | scal _ =>
        change (if (n == 64 && decide (r < cfg.numRegions)) = true then
          some [.ofKind (.optPtrOff r)] else none) = some vis at hchk
        peel1 hchk => _ hcond; rcases hchk with ⟨rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hr⟩; rcases hvb with ⟨rfl, _⟩
        apply hfin _ rfl
        rcases hva with ⟨_, ⟨rfl, rfl⟩ | ⟨_, ha1_eq, ha2_eq⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (hshift_sub hr off ha1_eq ha2_eq rfl).2⟩
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        exact checkSubBits_ptrDiff_sound henv hva hvb hchk
    | optPtrOff r =>
      cases kb with
      | scal _ =>
        change (if (n == 64 && decide (r < cfg.numRegions)) = true then
          some [.ofKind (.optPtrOff r)] else none) = some vis at hchk
        peel1 hchk => _ hcond; rcases hchk with ⟨rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨rfl, hr⟩; rcases hvb with ⟨rfl, _⟩
        apply hfin _ rfl
        rcases hva with ⟨_, rfl | rfl⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (by simp only [BitVec.sub_eq_add_neg]; ac_rfl)⟩
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        exact checkSubBits_ptrDiff_sound henv hva hvb hchk
    | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
      exact checkSubBits_ptrDiff_sound henv hva hvb hchk

theorem checkAddBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  peel1 hchk => va hai
  cases hbi : argInfo nv env (.bits n) b with
  | none => rw [hbi] at hchk; rcases va with ⟨ka, _, _, _⟩; cases ka <;> cases hchk
  | some vb =>
    rw [hbi] at hchk
    have hva := (argInfo_sound henv hai ha1 ha2).1
    have hvb := (argInfo_sound henv hbi hb1 hb2).1
    rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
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
          exact ⟨rfl, henv.push_ofKind (checkAddPtrScal_sound hvp h1 ha' hb')⟩
        | none =>
          rw [h1] at hc
          cases h2 : checkAddPtrScal cfg kb' ka' with
          | none => rw [h2] at hc; cases hc
          | some kr =>
            rw [h2] at hc; cases hc
            rw [BitVec.add_comm a₁ b₁, BitVec.add_comm a₂ b₂]
            exact ⟨rfl, henv.push_ofKind (checkAddPtrScal_sound hvp h2 hb' ha')⟩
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
                    | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _
                      | invBaseCap _ => trivial
                  | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _
                    | invBaseCap _ => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
                  exact hptr (.scal sa) _ hva hvb hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
                exact hptr _ kb hva hvb hchk

theorem checkAndBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  peel1 hchk => va hai
  cases hbi : argInfo nv env (.bits n) b with
  | none =>
    rw [hbi] at hchk; rcases va with ⟨ka, _, _, _⟩
    cases ka <;> (try cases ‹ScalInfo›) <;> cases hchk
  | some vb =>
    rw [hbi] at hchk
    have hva := (argInfo_sound henv hai ha1 ha2).1
    have hvb := (argInfo_sound henv hbi hb1 hb2).1
    rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
    dsimp only at hchk hva hvb
    cases ka with
    | scal sa =>
      cases kb with
      | scal sb =>
        cases hchk
        rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
        have hl := ScalRel.zero_lo_of_le (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
          (v := a₁) (v' := a₁ &&& b₁) (by rw [BitVec.toNat_and]; exact Nat.and_le_left)
        have hr := ScalRel.zero_lo_of_le (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
          (v := b₁) (v' := a₁ &&& b₁) (by rw [BitVec.toNat_and]; exact Nat.and_le_right)
        refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
        cases sa <;> cases sb <;> try first
          | exact hl.1 hsa | exact hr.1 hsb | exact hl.2.1 hsa | exact hr.2.1 hsb
          | exact hl.2.2.1 hsa | exact hr.2.2.1 hsb | exact hl.2.2.2 hsa | exact hr.2.2.2 hsb
          | trivial
        case range.range lo₁ hi₁ _ lo₂ hi₂ _ =>
          dsimp only [ScalRel] at hsa hsb; dsimp only; split
          · next heq =>
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            have htn : (a₁ &&& b₁).toNat = lo₁ &&& lo₂ := by
              rw [BitVec.toNat_and, show a₁.toNat = lo₁ by omega, show b₁.toNat = lo₂ by omega]
            dsimp only [ScalRel]; rw [htn]; exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩
          · exact ⟨Nat.zero_le _, Nat.le_min.mpr
              ⟨by rw [BitVec.toNat_and]
                  have := Nat.and_le_left (n := a₁.toNat) (m := b₁.toNat); omega,
               by rw [BitVec.toNat_and]
                  have := Nat.and_le_right (n := a₁.toNat) (m := b₁.toNat); omega⟩,
              Nat.one_dvd _⟩
      | ptr _ _ | hdr _ _ _ _ =>
        cases sa with
        | range m m' _ =>
          rcases hva with ⟨rfl, hlo, hhi, _⟩
          dsimp only at hchk
          peel1 hchk => _ hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩; peel1 hchk => kr hpm; rcases hchk with ⟨rfl⟩
          rw [BitVec.and_comm a₁ b₁, BitVec.and_comm a₁ b₂]
          exact ⟨rfl, henv.push_ofKind (checkAndPtrMask_sound hvp hpm hvb (by omega))⟩
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hchk
      | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        cases sa with
        | range _ _ _ => dsimp only at hchk; peel1 hchk => _ hcond
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hchk
    | ptr _ _ | hdr _ _ _ _ =>
      cases kb with
      | scal sb =>
        cases sb with
        | range m m' _ =>
          rcases hvb with ⟨rfl, hlo, hhi, _⟩
          dsimp only at hchk
          peel1 hchk => _ hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩; peel1 hchk => kr hpm; rcases hchk with ⟨rfl⟩
          exact ⟨rfl, henv.push_ofKind (checkAndPtrMask_sound hvp hpm hva (by omega))⟩
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hchk
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases hchk
    | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
      cases kb with
      | scal sb =>
        cases sb with
        | range _ _ _ => dsimp only at hchk; peel1 hchk => _ hcond
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hchk
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases hchk

theorem checkShlBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  peel1 hchk => va hai
  cases hbi : argInfo nv env (.bits n) b with
  | none => rw [hbi] at hchk; rcases va with ⟨ka, _, _, _⟩; cases ka <;> cases hchk
  | some vb =>
    rw [hbi] at hchk
    have hva := (argInfo_sound henv hai ha1 ha2).1
    have hvb := (argInfo_sound henv hbi hb1 hb2).1
    rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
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
          | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
        cases hchk
    | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
      cases hchk

theorem checkLshrBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  peel1 hchk => va hai
  cases hbi : argInfo nv env (.bits n) b with
  | none => rw [hbi] at hchk; rcases va with ⟨ka, _, _, _⟩; cases ka <;> cases hchk
  | some vb =>
    rw [hbi] at hchk
    have hva := (argInfo_sound henv hai ha1 ha2).1
    have hvb := (argInfo_sound henv hbi hb1 hb2).1
    rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
    dsimp only at hchk hva hvb
    cases ka with
    | scal sa =>
      cases kb with
      | scal sb =>
        cases hchk
        rcases hva with ⟨rfl, hsa⟩; rcases hvb with ⟨rfl, hsb⟩
        have hle_s : (a₁ >>> (b₁.toNat % n)).toNat ≤ a₁.toNat := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
        have hl := ScalRel.zero_lo_of_le (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
          (v := a₁) (v' := a₁ >>> (b₁.toNat % n)) hle_s
        refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
        cases sb with
        | range k k' _ =>
          cases sa with
          | range lo hi _ =>
            dsimp only [ScalRel] at hsa hsb; dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨rfl, hkn⟩, _⟩; rcases hsb with ⟨hbl, hbh, _⟩
              have hsh : (a₁ >>> (b₁.toNat % n)).toNat = a₁.toNat / 2 ^ k := by
                rw [show b₁.toNat = k by omega, Nat.mod_eq_of_lt hkn,
                  BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              dsimp only [ScalRel]; rw [hsh]
              exact ⟨Nat.div_le_div_right hsa.1, Nat.div_le_div_right hsa.2.1, Nat.one_dvd _⟩
          | regCap r _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨_, rfl⟩
              have h := hl.1 hsa; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
          | totalCap _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨_, rfl⟩
              have h := hl.2.1 hsa; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
          | baseCap r _ =>
            dsimp only; split <;> try trivial
            next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨_, rfl⟩
              have h := hl.2.2.1 hsa; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
          | any | invTotalCap | invBaseCap _ => trivial
        | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
          cases sa <;> trivial
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases hchk
    | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases hchk

theorem checkMulBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, lift2] at he₁ he₂
  simp only [Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  peel1 hchk => va hai
  cases hbi : argInfo nv env (.bits n) b with
  | none => rw [hbi] at hchk; rcases va with ⟨ka, _, _, _⟩; cases ka <;> cases hchk
  | some vb =>
    rw [hbi] at hchk
    have hva := (argInfo_sound henv hai ha1 ha2).1
    have hvb := (argInfo_sound henv hbi hb1 hb2).1
    rcases va with ⟨ka, _, _, _⟩; rcases vb with ⟨kb, _, _, _⟩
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
                    | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _
                      | invBaseCap _ => trivial
                  | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _
                    | invBaseCap _ => trivial
                | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
                  cases hchk
              | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
      | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
                cases hchk

theorem checkCmpBool_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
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
  peel1 he₁ => a₁ ha1; peel1 he₁ => b₁ hb1
  peel1 he₂ => a₂ ha2; peel1 he₂ => b₂ hb2
  dsimp only [OpCode.eval?, liftCmp] at he₁ he₂
  simp only [cast_eq, Option.some.injEq] at he₁ he₂
  subst he₁; subst he₂
  dsimp only [checkOpCode] at hchk
  peel1 hchk => va hai; peel1 hchk => vb hbi
  peel1 hchk => _ hcond
  simp only [Bool.and_eq_true] at hcond
  cases hchk
  obtain ⟨hva, _, hbra⟩ := argInfo_sound henv hai ha1 ha2
  obtain ⟨hvb, _, hbrb⟩ := argInfo_sound henv hbi hb1 hb2
  have hea : a₁ = a₂ := by
    have hka := hcond.1
    cases hk : va.kind <;> rw [hk] at hka hva
    · exact hva.1
    all_goals dsimp only [RKind.isScal] at hka; cases hka
  have heb : b₁ = b₂ := by
    have hkb := hcond.2
    cases hk : vb.kind <;> rw [hk] at hkb hvb
    · exact hvb.1
    all_goals dsimp only [RKind.isScal] at hkb; cases hkb
  subst hea; subst heb
  obtain ⟨hat, haf, hakb⟩ := hbra rfl
  obtain ⟨hbt, hbf, hbkb⟩ := hbrb rfl
  simp only [cast_eq] at hat haf hakb hbt hbf hbkb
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
        refine ⟨fun hres ref href => by
            cases a₁ <;> dsimp only [CmpOp.evalBool] at hres <;>
              cases hres <;> first | exact hat rfl ref href | exact haf rfl ref href,
          fun hres ref href => by
            cases a₁ <;> dsimp only [CmpOp.evalBool] at hres <;>
              cases hres <;> first | exact hat rfl ref href | exact haf rfl ref href,
          fun kb hkb => ?_⟩
        first
        | (have := hakb kb hkb; subst this; cases a₁ <;> rfl)
        | ((try dsimp only [Option.map] at hkb); peel1 hkb => kb0 hkb0; cases hkb
           have := hakb kb0 hkb0; subst this; cases a₁ <;> rfl)
  | imm av =>
    dsimp only [evalArg] at ha1; cases ha1
    cases b with
    | imm _ => cases a₁ <;> cases o <;> exact hnoRef _ rfl
    | var _ =>
      cases a₁ <;> cases o <;> try exact hnoRef _ rfl
      all_goals
        refine ⟨rfl, henv.push ⟨rfl, trivial⟩ (fun _ => ?_)⟩
        simp only [cast_eq]
        refine ⟨fun hres ref href => by
            cases b₁ <;> dsimp only [CmpOp.evalBool] at hres <;>
              cases hres <;> first | exact hbt rfl ref href | exact hbf rfl ref href,
          fun hres ref href => by
            cases b₁ <;> dsimp only [CmpOp.evalBool] at hres <;>
              cases hres <;> first | exact hbt rfl ref href | exact hbf rfl ref href,
          fun kb hkb => ?_⟩
        first
        | (have := hbkb kb hkb; subst this; cases b₁ <;> rfl)
        | ((try dsimp only [Option.map] at hkb); peel1 hkb => kb0 hkb0; cases hkb
           have := hbkb kb0 hkb0; subst this; cases b₁ <;> rfl)


end

end LeanQbe.T
